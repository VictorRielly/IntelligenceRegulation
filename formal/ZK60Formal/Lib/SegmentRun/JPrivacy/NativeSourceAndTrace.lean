/-
D102 Step 7 — J9 Privacy Lane (Milestone 3):
Shared-Sample Base-Word Source-Filler Conditioning (`JNativeL1Data`) &
`JHonest.ScheduledTrace` → `JPrivacy.Leakage.IsComplete28Trace` / `jCompletedReceipt` Bridge.

Closes two remaining structural gaps identified during Milestone 2 review:
1. **Shared-sample source-filler conditioning (Astra 2026-12-05T01:41:18Z):**
   In `Level1View.lean`, W2 extension-field switch fillers (`z.1.2`) were coupled directly to
   each tower's coins, while base-word source fillers (`524,180` J mask-row words and
   `26 × (392,994 A + 720,808 H)` block source words) were appended outside `buildJ`/`buildB`.
   This module conditions on the common uniform source-filler vectors `fJ` and `fB` via
   `Privacy.twoLevel_joint_law_eq`, allowing `buildJ d m fJ` and `buildB k d m (fB k)` to
   depend directly on the exact same sampled base-word source fillers exposed in the view.
   As a result, ALL FIVE Profile J filler classes (`524,180` J mask-row, `15,823` J W2 switch,
   `26 × (392,994 A + 720,808 H)` block source, and `26 × 32,203` block W2 switch) are now
   jointly hidden on the EXACT coin samples that feed the committed source matrices and towers.
2. **ScheduledTrace → `IsComplete28Trace` & `jCompletedReceipt` bridge:**
   Connects Sol's merged `JHonest.ScheduledTrace.scheduledCompletedFrames_structural` directly
   to J9's `IsComplete28Trace` and `jCompletedReceipt` observation channel, proving both
   28-frame / `Cursor.done` / exact-`orderedCursors` completeness on success and atomic
   prefix suppression on refusal (including a 27-frame OUT-C refusal fixture).

Remaining producer-side obligations (to be instantiated once J8's complete 28-segment
concrete producer lands): concrete `hπ`, `hdecomp`, and native `ZkRng::fp` / seeded
expander `hSamp`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.Level1View
import ZK60Formal.Lib.SegmentRun.JPrivacy.Leakage
import ZK60Formal.Lib.SegmentRun.JHonest.ScheduledTrace

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace

open scoped BigOperators ENNReal
open ZK60.Circuit (GF)
open ZK60.Exec
open ZK60.B6b
open ZK60.J (blocks sites segments)
open ZK60.Lib
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ScheduledTrace
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.HonestShield
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU ClsStmt ClsReceipt)

/-! ## 1. Shared-Sample Base-Word Source-Filler Conditioning -/

private theorem cond_on_source_fill_opaque {Fill Inner V : Type}
    [Fintype Fill] [Nonempty Fill] [Fintype Inner] [Nonempty Inner]
    (view1 view2 : Fill → Inner → V)
    (h : ∀ f : Fill, (PMF.uniformOfFintype Inner).map (view1 f) = (PMF.uniformOfFintype Inner).map (view2 f)) :
    (PMF.uniformOfFintype (Fill × Inner)).map (fun z => (z.1, view1 z.1 z.2))
      = (PMF.uniformOfFintype (Fill × Inner)).map (fun z => (z.1, view2 z.1 z.2)) :=
  Privacy.twoLevel_joint_law_eq id id view1 view2 rfl h

private theorem prod_law_eq_native {A B V₁ V₂ : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f f' : A → V₁) (g g' : B → V₂)
    (hf : (PMF.uniformOfFintype A).map f = (PMF.uniformOfFintype A).map f')
    (hg : (PMF.uniformOfFintype B).map g = (PMF.uniformOfFintype B).map g') :
    (PMF.uniformOfFintype (A × B)).map (fun z => (f z.1, g z.2))
      = (PMF.uniformOfFintype (A × B)).map (fun z => (f' z.1, g' z.2)) :=
  Privacy.twoLevel_joint_law_eq f f' (fun _ => g) (fun _ => g') hf (fun _ => hg)

private theorem pi_law_eq_native (n : ℕ) {B V : Fin n → Type}
    [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]
    {f f' : (k : Fin n) → B k → V k}
    (h : ∀ k, (PMF.uniformOfFintype (B k)).map (f k) = (PMF.uniformOfFintype (B k)).map (f' k)) :
    (PMF.uniformOfFintype ((k : Fin n) → B k)).map (fun c k => f k (c k))
      = (PMF.uniformOfFintype ((k : Fin n) → B k)).map (fun c k => f' k (c k)) :=
  Privacy.pi_joint_law_eq n f f' h

/-- **Shared-sample J boundary tower hiding (`524,180` J mask-row base fill `fJ` passed directly
into `buildJ d m fJ` + 54 executable J8 `SelectedTerminal`s + shared `15,823`-word W2 switch fill
`z.1.2` + full 4-rung `ZK60.J.tower` view).** -/
theorem jExec54_boundaryTower_sharedSourceFill_law_eq {Dt : Type}
    (h : shdP_K) (hh : h ≠ 0)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (hcosJ : (ChainAt.cons rJ restJ).Coset h) (hhonJ : (ChainAt.cons rJ restJ).Honest)
    (ts : Dt → Fin sites → SelectedTerminal)
    (heval : ∀ d i, (ts d i).eval.Canon)
    (hok : ∀ d i, ChallengesOk (ts d i))
    (hpub : ∀ d d', SameChallenges (ts d) (ts d'))
    (buildJ : Dt → (Fin sites → GF × GF) → (Fin pairFillerCount → GF) →
      HeadData shdP_K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (batWJ : Fin sites → shdP_K)
    (hclaimJ : ∀ (fJ : Fin pairFillerCount → GF) d m,
      (ChainAt.cons rJ restJ).claim (buildJ d m fJ) =
        ∑ i : Fin sites, batWJ i * execTerminals shdP_U (ts d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (ts d) z.2.1,
            (z.2.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d z.2.1 z.1) z.2.2))))
      = (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (ts d') z.2.1,
            (z.2.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d' z.2.1 z.1) z.2.2)))) := by
  have hDown := tower_with_first_fill rJ restJ shdP_two_ne_zero
    (jointTower_ok_of_coset hh rJ restJ hcosJ hhonJ)
  exact cond_on_source_fill_opaque
    (Fill := Fin pairFillerCount → GF)
    (Inner := (Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins)
    (fun fJ p => (execTerminals shdP_U (ts d) p.1,
      (p.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d p.1 fJ) p.2)))
    (fun fJ p => (execTerminals shdP_U (ts d') p.1,
      (p.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d' p.1 fJ) p.2)))
    (fun fJ => by
      have hStage := execTerminals_stageShift shdP_finrank shdP_U shdP_hU ts heval hok hpub
        (fun y m => buildJ y m fJ) (ChainAt.cons rJ restJ).claim
        (fun y => ∑ i : Fin sites, batWJ i * y i) (hclaimJ fJ)
      exact (hStage.cons hDown) d d' rfl)

/-- Base-word initial A/H source filler coins for one `/2` compact block (`392,994` A + `720,808` H). -/
abbrev OneBlkSourceFill : Type :=
  (Fin jBlkAFiller → GF) × (Fin jBlkHFiller → GF)

/-- **Shared-sample `/2` block tower hiding (`(392,994 A, 720,808 H)` base-word source fill `fB`
passed directly into `buildB d m fB` + 155 compact A/H sites + shared `32,203`-word W2 switch
fill `z.1.2` + full 4-rung `blockTowerV2` view).** -/
theorem jBlockTowerV2_sharedSourceFill_law_eq {Dt : Type}
    (h : shdP_K) (hh : h ≠ 0)
    (rB : JBlkFirstRung) (restB : JBlkTailChain)
    (hcosB : (ChainAt.cons rB restB).Coset h) (hhonB : (ChainAt.cons rB restB).Honest)
    (cd : Fin blkTowerSites → shdP_K) {cm : Fin blkTowerSites → shdP_K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin blkTowerSites → shdP_K)
    (buildB : Dt → (Fin blkTowerSites → GF × GF) → OneBlkSourceFill →
      HeadData shdP_K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)
    (batW : Fin blkTowerSites → shdP_K)
    (hclaim : ∀ (fB : OneBlkSourceFill) d m,
      (ChainAt.cons rB restB).claim (buildB d m fB) =
        ∑ i : Fin blkTowerSites, batW i * compactTerminals shdP_U cd cm (evalOf d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype (OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins))).map
        (fun z => (z.1,
          (compactTerminals shdP_U cd cm (evalOf d) z.2.1,
            (z.2.2.1.2, (ChainAt.cons rB restB).view (buildB d z.2.1 z.1) z.2.2))))
      = (PMF.uniformOfFintype (OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins))).map
        (fun z => (z.1,
          (compactTerminals shdP_U cd cm (evalOf d') z.2.1,
            (z.2.2.1.2, (ChainAt.cons rB restB).view (buildB d' z.2.1 z.1) z.2.2)))) :=
  cond_on_source_fill_opaque
    (Fill := OneBlkSourceFill)
    (Inner := (Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins)
    (fun fB p => (compactTerminals shdP_U cd cm (evalOf d) p.1,
      (p.2.1.2, (ChainAt.cons rB restB).view (buildB d p.1 fB) p.2)))
    (fun fB p => (compactTerminals shdP_U cd cm (evalOf d') p.1,
      (p.2.1.2, (ChainAt.cons rB restB).view (buildB d' p.1 fB) p.2)))
    (fun fB => jBlockTowerV2_with_w2fill_joint_law_eq shdP_finrank shdP_hU shdP_two_ne_zero
      h hh rB restB hcosB hhonB cd hcm evalOf (fun y m => buildB y m fB) batW (hclaim fB) d d')

/-! ## 2. Native Shared-Source Complete Level-1 & Two-Level View Hiding -/

/-- Native shared-source Level-1 coins: 5 endpoint PCS tables + J boundary (shared mask fill `fJ`
× 54 pairs × J tower coins) + 26 blocks (each: shared A/H source fill `fB` × 155 pairs × block
tower coins). -/
abbrev JNativeL1Coins (E : JEndpointPcsSpec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) : Type :=
  JEndpointPcsCoins E ×
    (((Fin pairFillerCount → GF) × ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins)) ×
      ((k : Fin blocks) → OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins)))

/-- Native shared-source Level-1 view exposing every base-word source filler and W2 extension
switch filler directly on the exact coin sample that feeds its committed matrix/tower. -/
abbrev JNativeL1View (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK)
    (rJ : JJointFirstRung) (rB : Fin blocks → JBlkFirstRung) : Type :=
  JEndpointPcsView E ks ×
    (((Fin pairFillerCount → GF) ×
        ((Fin sites → shdP_K) ×
          ((Fin rJ.fl → shdP_K) ×
            ChainAt.ViewT shdP_K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape))) ×
      ((k : Fin blocks) → OneBlkSourceFill ×
        ((Fin blkTowerSites → shdP_K) ×
          ((Fin (rB k).fl → shdP_K) ×
            ChainAt.ViewT shdP_K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape))))

/-- Native shared-source Level-1 data: identical to `JL1Data`, except `buildJ` and `buildB k`
explicitly consume the sampled base-word source filler vectors `fJ` and `fB`. -/
structure JNativeL1Data (Dt : Type) (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) where
  endpoints : JEndpointPcsData Dt E ks
  cosetH : shdP_K
  hCosetH : cosetH ≠ 0
  hcosJ : (ChainAt.cons rJ restJ).Coset cosetH
  hhonJ : (ChainAt.cons rJ restJ).Honest
  tsJ : Dt → Fin sites → SelectedTerminal
  hevalJ : ∀ d i, (tsJ d i).eval.Canon
  hokJ : ∀ d i, ChallengesOk (tsJ d i)
  hpubJ : ∀ d d', SameChallenges (tsJ d) (tsJ d')
  buildJ : Dt → (Fin sites → GF × GF) → (Fin pairFillerCount → GF) →
    HeadData shdP_K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape
  batWJ : Fin sites → shdP_K
  hclaimJ : ∀ fJ d m,
    (ChainAt.cons rJ restJ).claim (buildJ d m fJ) =
      ∑ i : Fin sites, batWJ i * execTerminals shdP_U (tsJ d) m i
  hcosB : ∀ k, (ChainAt.cons (rB k) (restB k)).Coset cosetH
  hhonB : ∀ k, (ChainAt.cons (rB k) (restB k)).Honest
  cdB : Fin blocks → Fin blkTowerSites → shdP_K
  cmB : Fin blocks → Fin blkTowerSites → shdP_K
  hcmB : ∀ k i, cmB k i ≠ 0
  evalB : Fin blocks → Dt → Fin blkTowerSites → shdP_K
  buildB : (k : Fin blocks) → Dt → (Fin blkTowerSites → GF × GF) → OneBlkSourceFill →
    HeadData shdP_K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape
  batWB : Fin blocks → Fin blkTowerSites → shdP_K
  hclaimB : ∀ k fB d m,
    (ChainAt.cons (rB k) (restB k)).claim (buildB k d m fB) =
      ∑ i : Fin blkTowerSites, batWB k i * compactTerminals shdP_U (cdB k) (cmB k) (evalB k d) m i

noncomputable def JNativeL1Data.view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (D : JNativeL1Data Dt E ks rJ restJ rB restB) (d : Dt) (ω₁ : JNativeL1Coins E rJ restJ rB restB) :
    JNativeL1View E ks rJ rB :=
  (D.endpoints.view d ω₁.1,
    ((ω₁.2.1.1,
      (execTerminals shdP_U (D.tsJ d) ω₁.2.1.2.1,
        (ω₁.2.1.2.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d ω₁.2.1.2.1 ω₁.2.1.1) ω₁.2.1.2.2))),
     fun k =>
      ((ω₁.2.2 k).1,
        (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (ω₁.2.2 k).2.1,
          ((ω₁.2.2 k).2.2.1.2,
            (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (ω₁.2.2 k).2.1 (ω₁.2.2 k).1)
              (ω₁.2.2 k).2.2)))))

/-- **Native shared-source Level-1 joint law independence (`jNativeL1_law_eq`)**:
every base-word source filler and every W2 extension switch filler is coupled to the exact coin
sample feeding its committed matrix/tower across all 60 Level-1 wire groups. -/
theorem jNativeL1_law_eq {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (D : JNativeL1Data Dt E ks rJ restJ rB restB) (d d' : Dt) :
    (PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB)).map (D.view d)
      = (PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB)).map (D.view d') := by
  have hEnd := jEndpointPcs_law_eq D.endpoints d d'
  have hJoint := jExec54_boundaryTower_sharedSourceFill_law_eq D.cosetH D.hCosetH
    rJ restJ D.hcosJ D.hhonJ D.tsJ D.hevalJ D.hokJ D.hpubJ D.buildJ D.batWJ D.hclaimJ d d'
  have hBlks := pi_law_eq_native blocks
    (B := fun k => OneBlkSourceFill ×
      ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins))
    (fun k => jBlockTowerV2_sharedSourceFill_law_eq D.cosetH D.hCosetH
      (rB k) (restB k) (D.hcosB k) (D.hhonB k)
      (D.cdB k) (D.hcmB k) (D.evalB k) (D.buildB k) (D.batWB k) (D.hclaimB k) d d')
  have hTowers := prod_law_eq_native
    (A := (Fin pairFillerCount → GF) × ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))
    (B := (k : Fin blocks) → OneBlkSourceFill ×
      ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins))
    (fun z => (z.1, (execTerminals shdP_U (D.tsJ d) z.2.1,
      (z.2.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d z.2.1 z.1) z.2.2))))
    (fun z => (z.1, (execTerminals shdP_U (D.tsJ d') z.2.1,
      (z.2.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d' z.2.1 z.1) z.2.2))))
    (fun c k => ((c k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (c k).2.1,
      ((c k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (c k).2.1 (c k).1) (c k).2.2))))
    (fun c k => ((c k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (c k).2.1,
      ((c k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d' (c k).2.1 (c k).1) (c k).2.2))))
    hJoint hBlks
  exact prod_law_eq_native
    (A := JEndpointPcsCoins E)
    (B := ((Fin pairFillerCount → GF) × ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins)) ×
      ((k : Fin blocks) → OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins)))
    (D.endpoints.view d) (D.endpoints.view d')
    (fun z => ((z.1.1, (execTerminals shdP_U (D.tsJ d) z.1.2.1,
        (z.1.2.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d z.1.2.1 z.1.1) z.1.2.2))),
      fun k => ((z.2 k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (z.2 k).2.1,
        ((z.2 k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (z.2 k).2.1 (z.2 k).1) (z.2 k).2.2)))))
    (fun z => ((z.1.1, (execTerminals shdP_U (D.tsJ d') z.1.2.1,
        (z.1.2.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d' z.1.2.1 z.1.1) z.1.2.2))),
      fun k => ((z.2 k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (z.2 k).2.1,
        ((z.2 k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d' (z.2 k).2.1 (z.2 k).1) (z.2 k).2.2)))))
    hEnd hTowers

/-- **Native shared-source two-level Profile J view hiding (`jNativeTwoLevel_law_eq`)**:
composes `jNativeL1_law_eq` with `HonestShieldZKView.shdL2_cond_law_eq` (all 28 segments) via
`HonestShieldZKView.twoLevel_law_eq_of_cond`. -/
theorem jNativeTwoLevel_law_eq {Dt : Type} {E : JEndpointPcsSpec} {L2 : ShdL2Spec}
    {ks : JEndpointPcsOpenK} {qs : Fin 28 → ℕ}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1Data Dt E ks rJ restJ rB restB)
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
    (jNativeL1_law_eq D1 d d')
    (fun d₁ d₂ ω₁ ω₁' hX => shdL2_cond_law_eq shdP_two_ne_zero shdP_U_not_mem_range shdP_hU hc D2 d₁ d₂ ω₁ ω₁' hX)

/-- **Native shared-source two-level `hHV` composition (`jNativeTwoLevel_hHV`)**:
lifts `jNativeTwoLevel_law_eq` through any uniform coin projection `π` and deterministic
transcript rebuilder `build` to the exact `hHV` equality consumed by `JPrivacy.j_hHV_of_witness`. -/
theorem jNativeTwoLevel_hHV {X Coins Out : Type} [Fintype Coins] [Nonempty Coins]
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)
    (hπ : (PMF.uniformOfFintype Coins).map π =
      PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1Data X E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K X
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (build : JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) → Out)
    (outOf : X → Coins → Out)
    (hdecomp : ∀ x c, outOf x c = build (D1.view x (π c).1, fun s => (D2 s).view x (π c).1 ((π c).2 s)))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (outOf x) = (PMF.uniformOfFintype Coins).map (outOf x') := by
  have hrew : ∀ y : X, (PMF.uniformOfFintype Coins).map (outOf y)
      = ((PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)).map
          (fun z => (D1.view y z.1, fun s => (D2 s).view y z.1 (z.2 s)))).map build := by
    intro y
    have hfun : outOf y = build ∘ (fun z : JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2 =>
        (D1.view y z.1, fun s => (D2 s).view y z.1 (z.2 s))) ∘ π := by
      funext c; exact hdecomp y c
    rw [hfun, ← PMF.map_comp, ← PMF.map_comp, hπ]
  rw [hrew x, hrew x', jNativeTwoLevel_law_eq hc D1 D2 x x']

/-! ## 3. `JHonest.ScheduledTrace` → `IsComplete28Trace` & `jCompletedReceipt` Bridge -/

section TraceBridge

open JRunInterface (Cursor Frame State orderedCursors)

/-- Any successful scheduled J8 trace satisfies J9's full 28-frame completion predicate
`IsComplete28Trace` AND visits the exact deployed cursor sequence `orderedCursors ++ [.done]`. -/
theorem scheduled_isComplete28Trace {Ω Owner Θ : Type}
    (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s : State Owner) (frames : List Frame)
    (h : JRunInterface.completedFrames (runTrace ω (scheduledParts p) s) = .ok frames) :
    IsComplete28Trace (runTrace ω (scheduledParts p) s) ∧
      (runTrace ω (scheduledParts p) s).visitedStates.map State.cursor = orderedCursors ++ [.done] := by
  obtain ⟨hlen, hdone, hvis⟩ := scheduledCompletedFrames_structural p ω s frames h
  exact ⟨⟨frames, h, hlen, hdone⟩, hvis⟩

/-- On a successful scheduled trace, `jCompletedReceipt` emits `(stmt, frames)` with
`frames.length = 28` and `endState.cursor = .done`. -/
theorem jCompletedReceipt_of_scheduled_ok {Hdr Ω Owner Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s : State Owner) (frames : List Frame)
    (h : JRunInterface.completedFrames (runTrace ω (scheduledParts p) s) = .ok frames) :
    jCompletedReceipt stmt refused (runTrace ω (scheduledParts p) s) = (stmt, frames) ∧
      IsComplete28Trace (runTrace ω (scheduledParts p) s) := by
  have hc := (scheduled_isComplete28Trace p ω s frames h).1
  exact ⟨by unfold jCompletedReceipt; rw [h], hc⟩

/-- On refusal at any scheduled step (including OUT-C after 27 completed frames),
`jCompletedReceipt` atomically suppresses the entire private frame prefix and outputs `(refused, [])`. -/
theorem jCompletedReceipt_of_scheduled_refusal {Hdr Ω Owner Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s : State Owner)
    (h : JRunInterface.completedFrames (runTrace ω (scheduledParts p) s) = .error ()) :
    jCompletedReceipt stmt refused (runTrace ω (scheduledParts p) s) = (refused, []) :=
  jCompletedReceipt_of_abort_suppresses_prefix stmt refused _ h

end TraceBridge

/-! ## 4. Non-Vacuity Witness (Completeness + 27-Frame OUT-C Refusal Suppression) -/

private def sampleDig : Dig := ⟨List.replicate 32 0, by simp⟩
private def sampleStart : JRunInterface.State Unit :=
  ⟨.inC, ⟨sampleDig, 0, none⟩, sampleDig, none, ⟨0, []⟩, ()⟩

private noncomputable def sampleRefEvent : RefusalEvent Bool Unit :=
  ⟨fun rej => rej = true, ⟨"J9 trace bridge fixture: OUT-C refusal", fun _ => 1⟩⟩

private noncomputable def samplePart (c : JRunInterface.Cursor) :
    TracedSegment Bool (JRunInterface.State Unit) JRunInterface.Frame Unit where
  step rej s := if rej = true ∧ c = .outC then .error () else .ok (s, [UInt8.ofNat (c.wireIndex.getD 255)])
  ready _ _ := True
  events := [sampleRefEvent]
  cover rej _ _ he := by
    by_cases h : rej = true
    · exact ⟨sampleRefEvent, List.mem_cons_self, h⟩
    · simp [h] at he

private noncomputable def sampleTrace (rej : Bool) : Trace (JRunInterface.State Unit) JRunInterface.Frame :=
  runTrace rej (scheduledParts samplePart) sampleStart

private def sampleFrames : List JRunInterface.Frame := (List.range 28).map fun i => [UInt8.ofNat i]

set_option maxRecDepth 8192 in
private theorem sampleTrace_ok :
    JRunInterface.completedFrames (sampleTrace false) = .ok sampleFrames := by
  rfl

set_option maxRecDepth 8192 in
/-- Discriminating negative fixture on the scheduled 28-frame run: refusing at OUT-C produces a
27-frame private prefix that is completely suppressed (`(refused, [])`) by `jCompletedReceipt`. -/
theorem sampleTrace_outc_refusal_suppressed {Hdr : Type} (stmt refused : ClsStmt Hdr) :
    (sampleTrace true).frames.length = 27 ∧
    jCompletedReceipt stmt refused (sampleTrace true) = (refused, []) :=
  ⟨rfl, jCompletedReceipt_of_scheduled_refusal stmt refused samplePart true sampleStart rfl⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises rej := rej = false
  honestAccepts rej :=
    IsComplete28Trace (sampleTrace rej) ∧
      (sampleTrace rej).visitedStates.map JRunInterface.State.cursor =
        JRunInterface.orderedCursors ++ [.done]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false, rfl, scheduled_isComplete28Trace samplePart false sampleStart sampleFrames sampleTrace_ok⟩

end ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
