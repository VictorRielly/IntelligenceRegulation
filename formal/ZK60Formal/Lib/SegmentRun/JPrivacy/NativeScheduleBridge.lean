/-
D102 Step 7 — J9 Milestone 5: Direct Native FS Witness & Deployed 28-Segment
`OwnedSchedule` Custody-to-`compactTerminal` Bridge.

Closes two structural bridges directly above `SamplerBoundary`, `NativeSourceAndTrace`,
`TerminalBridge`, `OwnedSlot`, and `OwnedSchedule`:

1. **`JNativeFSWitness` (ZERO open `hL1` / `hL2` / `hHV` / `hzk` premises):**
   Packages the exact native Profile J Level-1/Level-2 view data (`JNativeL1Data` across all
   60 Level-1 groups and all 5 shared filler classes + `ShdSegL2Data` across all 28 segments),
   any uniform coin projection `π` (`hπ`), and deterministic receipt builder `build` (`hdecomp`).
   Constructively derives `hHV` via `jNativeTwoLevel_hHV`, then derives `ZeroKnowledge`,
   D63 `ZeroKnowledgeL` + `SemanticHidingL`, deterministic wire post-processing preservation
   (`encode ∘ build`), and the explicit native seeded-sampler transfer (`CoinExpanderIndist`).

2. **Deployed 28-segment `OwnedSchedule` pair accounting & `OwnedSlot` custody bridge:**
   - Proves exact deployed take counts across the installed selectors:
     `jIncSel` (`1`), 26× `ZK60.J.Blk.selected k` (`2` each), and `jOutcSel` (`1`), totaling
     `1 + 26 * 2 + 1 = 54 = sites`, with out-of-range block `k = 26` taking `0` (negative control).
   - Proves pointwise that every successful `OwnedSlot.proveFromPrepared` step against
     `preparedSourceOf msg hm m` consumes the exact indexed canonical mask pair
     `pairToFp2 (m ⟨pairs.next, hlt⟩)`, emits a terminal word whose `Fp2.toK U` equals
     `ZK60.J.compactTerminal U ... (m ⟨pairs.next, hlt⟩)`, and strictly increments `pairs.next`
     (guaranteeing linear non-reuse across all 54 boundary sites).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SamplerBoundary
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.NativeScheduleBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.Block ZK60.Exec ZK60.Hiding ZK60.HonestShield
open ZK60.ZKW16 (FSModel standin zkStep zk_within_target_of_shape)
open ZK60.D76 (LeaksAtMost)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.SamplerBoundary

/-! ## 1. Direct `JNativeFSWitness` (Zero Open `hL1` / `hL2` / `hHV` / `hzk`) -/

open Classical in
/-- **Direct native Profile J per-receipt FS witness**:
unlike the abstract `JRunFSWitness`, carries NO `hL1`, `hL2`, `hHV`, or `hzk` hypotheses.
Instead, supplies the concrete `JNativeL1Data` (60 Level-1 groups + 5 shared filler classes)
and `ShdSegL2Data` (28 segments), a uniform coin projection `π`, and deterministic receipt
rebuilder `build`; `hHV` is proved constructively via `jNativeTwoLevel_hHV`. -/
structure JNativeFSWitness {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
    [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R)) where
  /-- Query-bounded oracle computation implementing `P.prove`. -/
  pOC : (classifyModelP R).Weights → (S.Tok → ℕ) → Coins → OC Q D (P.Stmt × P.Receipt)
  hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  /-- Fiat–Shamir receipt model matching `P.prove`. -/
  FM : (classifyModelP R).Weights → FSModel Q D (S.Tok → ℕ) Coins (P.Stmt × P.Receipt)
  hP : ∀ W H x c, P.prove H W x c = (FM W).prove H x c
  /-- Native Profile J Level-1 and Level-2 geometry parameters. -/
  E : JEndpointPcsSpec
  L2 : ShdL2Spec
  rJ : JJointFirstRung
  restJ : JJointTailChain
  rB : Fin blocks → JBlkFirstRung
  restB : Fin blocks → JBlkTailChain
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  /-- Uniform coin projection onto the native Level-1 × Level-2 product space. -/
  π : Coins → JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2
  hπ : (PMF.uniformOfFintype Coins).map π =
    PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)
  /-- Native Level-1 view data (endpoints + J boundary tower + 26 block towers + shared fillers). -/
  D1 : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) →
    JNativeL1Data (S.Tok → ℕ) E ks rJ restJ rB restB
  /-- Native Level-2 per-segment view data (28 CFS masked sumchecks + `M` openings). -/
  D2 : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (S.Tok → ℕ)
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      (D1 W v).view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s)
  /-- Deterministic receipt/wire rebuilder from the two-level native view. -/
  build : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) →
    JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) →
    P.Stmt × P.Receipt
  /-- Exact receipt factorization through `(D1, D2, build)` under `π`. -/
  hdecomp : ∀ W x v c,
    (FM W).out x c v =
      build W v ((D1 W v).view x (π c).1, fun s => (D2 W v s).view x (π c).1 ((π c).2 s))
  /-- Per-receipt programmed-point, collision, and hidden-leaf counts within `jZKShape`. -/
  K : (classifyModelP R).Weights → ℕ
  Kc : (classifyModelP R).Weights → ℕ
  KU : (classifyModelP R).Weights → ℕ
  hK : ∀ W x (H : Q → D) z,
    (Finset.univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ∃ i, (FM W).pts x s.1 H s.2 i = z)).card ≤ K W
  hKc : ∀ W x (H : Q → D),
    (Finset.univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ¬ Function.Injective ((FM W).pts x s.1 H s.2)
        ∨ ∃ i, (FM W).pts x s.1 H s.2 i ∈ (FM W).dep x s.1)).card ≤ Kc W
  hU : ∀ W (q₂ : ℕ) x (H : Q → D) (v : Fin (FM W).k → D)
    (Z' : (P.Stmt × P.Receipt) → Finset Q),
    (∀ o, (Z' o).card ≤ q₂) →
    (Finset.univ.filter (fun c =>
      ∃ i, ¬ (FM W).vis v i ∧ (FM W).pts x c H v i ∈ Z' ((FM W).out x c v))).card ≤ q₂ * KU W
  hrK : ∀ W, (K W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ jZKShape.δprog
  hrKc : ∀ W, (Kc W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ jZKShape.εcoll
  hrKU : ∀ W, (KU W : ℝ≥0∞) / Fintype.card Coins ≤ jZKShape.δhid

section NativeWitnessEndpoints

variable {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
  [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
  [Fintype Coins] [Nonempty Coins] [Inhabited Coins]

/-- **Constructive `hHV` from `JNativeFSWitness`**: derives exact per-challenge honest-verifier
law equality directly from `jNativeTwoLevel_hHV`, with ZERO open `hL1`/`hL2` hypotheses. -/
theorem jNativeFS_hHV (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JNativeFSWitness R P)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) (v : Fin (W.FM wt).k → D) :
    (PMF.uniformOfFintype Coins).map (fun c => (W.FM wt).out x c v) =
      (PMF.uniformOfFintype Coins).map
        (fun c => (W.FM wt).out
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c v) :=
  jNativeTwoLevel_hHV W.E W.L2 W.rJ W.restJ W.rB W.restB W.π W.hπ W.ks W.qs W.hc
    (W.D1 wt v) (W.D2 wt v) (W.build wt v) (fun y c => (W.FM wt).out y c v)
    (fun y c => W.hdecomp wt y v c) x _

/-- **Constructive `ZeroKnowledge` at `jPrivacyBudget` from `JNativeFSWitness`**. -/
theorem jNativeFS_zeroKnowledge (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JNativeFSWitness R P) :
    ZeroKnowledge (classifyModelP R) P (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
  have hbase := (zk_within_target_of_shape (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP (jNativeFS_hHV R P W)
    W.K W.Kc W.KU W.hK W.hKc W.hU W.hrK W.hrKc W.hrKU
    29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)).1
  have heq : (fun q R' => ∑ j ∈ Finset.range R', zkStep jZKShape q R' j) =
      (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
    funext q R'
    exact (jPrivacyBudget_total_eq q R').symm
  rwa [heq] at hbase

/-- **Tight `ZeroKnowledgeL` and `SemanticHidingL` at `jPrivacyBudget`** from `JNativeFSWitness`. -/
theorem jNativeFS_zkL_and_sem_tight (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JNativeFSWitness R P) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q => Budget.total jPrivacyBudget ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_and_sem_of_budget (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    jPrivacyBudget (jNativeFS_zeroKnowledge R P W) (fun _ _ _ _ => le_rfl)

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget`** from `JNativeFSWitness`,
with ZERO open `hL1`, `hL2`, `hHV`, or `hzk` premises. -/
theorem jNativeFS_zkL_and_sem_d63 (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JNativeFSWitness R P) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    (jNativeFS_zeroKnowledge R P W) (fun q R' _ hR' => jPrivacyBudget_le_d63 q R' hR')

/-- **Combined ideal D63 + explicit native sampler transfer from `JNativeFSWitness`**:
gives D63 privacy on ideal uniform `Coins` and explicit additive `jPrivacyBudget ++ Bsamp`
privacy on any native seeded sampler `expand` satisfying `CoinExpanderIndist`. -/
theorem jNativeFS_ideal_and_seeded {NativeCoins : Type}
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JNativeFSWitness R P)
    (expand : NativeCoins → Coins) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist P expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  ⟨jNativeFS_zkL_and_sem_d63 R geom P hf W,
   j_zkL_with_samplerTransfer P (jPublishedLeak R geom) expand jPrivacyBudget Bsamp hSamp
     (jNativeFS_zkL_and_sem_tight R geom P hf W).1⟩

omit [Inhabited Coins] in
/-- **Deterministic wire-framing preservation**: composing any deterministic wire encoder
`encode` (such as `InWire`/`OutWire`/`BlockWire`/`RetainedFrontier`/`Bookends` framing) onto
a two-level native view rebuilder `rawBuild` preserves `hHV` with no additional randomness. -/
theorem jNative_hHV_postprocess {X Mid Out : Type}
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
    (rawBuild : JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) → Mid)
    (encode : Mid → Out)
    (outOf : X → Coins → Out)
    (hdecomp : ∀ x c, outOf x c =
      encode (rawBuild (D1.view x (π c).1, fun s => (D2 s).view x (π c).1 ((π c).2 s))))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (outOf x) = (PMF.uniformOfFintype Coins).map (outOf x') :=
  jNativeTwoLevel_hHV E L2 rJ restJ rB restB π hπ ks qs hc D1 D2
    (encode ∘ rawBuild) outOf hdecomp x x'

end NativeWitnessEndpoints

/-! ## 2. Deployed 28-Segment `OwnedSchedule` Pair Counts & `OwnedSlot` Custody Bridge -/

private theorem scheduledSlotTakes_zero_of_none (sel : ℕ → Option Lane) :
    ∀ n s, (∀ j, s ≤ j → j < s + n → sel j = none) →
      OwnedSchedule.scheduledSlotTakes sel n s = 0
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have hs : sel s = none := h s (le_refl s) (by omega)
    have htail : OwnedSchedule.scheduledSlotTakes sel n (s + 1) = 0 :=
      scheduledSlotTakes_zero_of_none sel n (s + 1) (fun j h1 h2 => h j (by omega) (by omega))
    simp [OwnedSchedule.scheduledSlotTakes, hs, htail]

/-- Across any IN-C slot loop of length `ns ≥ 2`, `jIncSel` consumes exactly `1` boundary pair
(at slot `s = 1`, lane `.output`). -/
theorem jInc_scheduledSlotTakes (ns : ℕ) (hns : 2 ≤ ns) :
    OwnedSchedule.scheduledSlotTakes jIncSel ns 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hns
  simp only [OwnedSchedule.scheduledSlotTakes, jIncSel]
  have htail : OwnedSchedule.scheduledSlotTakes jIncSel m 2 = 0 :=
    scheduledSlotTakes_zero_of_none jIncSel m 2 (fun j h1 _ => by
      unfold jIncSel; exact ite_eq_right (fun h => by omega))
  simp [htail]

/-- Across any OUT-C slot loop of length `ns ≥ 1`, `jOutcSel` consumes exactly `1` boundary pair
(at slot `s = 0`, lane `.input`). -/
theorem jOutc_scheduledSlotTakes (ns : ℕ) (hns : 1 ≤ ns) :
    OwnedSchedule.scheduledSlotTakes jOutcSel ns 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hns
  simp only [OwnedSchedule.scheduledSlotTakes, jOutcSel]
  have htail : OwnedSchedule.scheduledSlotTakes jOutcSel m 1 = 0 :=
    scheduledSlotTakes_zero_of_none jOutcSel m 1 (fun j h1 _ => by
      unfold jOutcSel; exact ite_eq_right (fun h => by omega))
  simp [htail]

private theorem selected_block_in (k : ℕ) (hk : k < blocks) :
    selected k scIoIn = some .input := by
  have hs : ((Stage.block k).site .input).isSome = true := by
    simp [Stage.site, hk]
  simp [selected, hs]

private theorem selected_block_out (k : ℕ) (hk : k < blocks) :
    selected k scIoOut = some .output := by
  have hs : ((Stage.block k).site .output).isSome = true := by
    simp [Stage.site, hk]
  simp [selected, scIoIn, scIoOut, hs]

private theorem selected_block_other (k s : ℕ) (h1 : s ≠ scIoIn) (h2 : s ≠ scIoOut) :
    selected k s = none := by
  simp [selected, h1, h2]

private theorem scheduledSlotTakes_split (sel : ℕ → Option Lane) :
    ∀ a b s, OwnedSchedule.scheduledSlotTakes sel (a + b) s =
      OwnedSchedule.scheduledSlotTakes sel a s + OwnedSchedule.scheduledSlotTakes sel b (s + a)
  | 0, b, s => by simp [OwnedSchedule.scheduledSlotTakes]
  | a + 1, b, s => by
    rw [Nat.add_right_comm, OwnedSchedule.scheduledSlotTakes, scheduledSlotTakes_split sel a b (s + 1)]
    have hidx : s + 1 + a = s + (a + 1) := by omega
    rw [hidx, OwnedSchedule.scheduledSlotTakes, Nat.add_assoc]

/-- Across any deployed block `k : Fin 26` with `ns ≥ 23` slots, `ZK60.J.Blk.selected k`
consumes exactly `2` boundary pairs (at `scIoIn = 21` and `scIoOut = 22`). -/
theorem jBlk_scheduledSlotTakes (k : Fin blocks) (ns : ℕ) (hns : 23 ≤ ns) :
    OwnedSchedule.scheduledSlotTakes (selected k.val) ns 0 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hns
  have hsplit : m + 23 = 21 + (2 + m) := by omega
  rw [hsplit, scheduledSlotTakes_split]
  have hpre : OwnedSchedule.scheduledSlotTakes (selected k.val) 21 0 = 0 :=
    scheduledSlotTakes_zero_of_none (selected k.val) 21 0 (fun j _ hlt =>
      selected_block_other k.val j (by simp [scIoIn]; omega) (by simp [scIoOut]; omega))
  have hpost : OwnedSchedule.scheduledSlotTakes (selected k.val) m 23 = 0 :=
    scheduledSlotTakes_zero_of_none (selected k.val) m 23 (fun j hge _ =>
      selected_block_other k.val j (by simp [scIoIn]; omega) (by simp [scIoOut]; omega))
  have hin : selected k.val 21 = some .input := selected_block_in k.val k.isLt
  have hout : selected k.val 22 = some .output := selected_block_out k.val k.isLt
  rw [hpre, Nat.zero_add, Nat.zero_add, scheduledSlotTakes_split]
  simp [OwnedSchedule.scheduledSlotTakes, hin, hout, hpost]

/-- **Discriminating negative control**: an out-of-range block index `k = blocks = 26` has no
deployed stage sites (`(Stage.block 26).site _ = none`) and therefore consumes `0` pairs. -/
theorem jBlk_out_of_range_scheduledSlotTakes (ns : ℕ) :
    OwnedSchedule.scheduledSlotTakes (selected blocks) ns 0 = 0 := by
  apply scheduledSlotTakes_zero_of_none
  intro j _ _
  have h1 : ((Stage.block blocks).site .input).isSome = false := by
    simp [Stage.site, blocks]
  have h2 : ((Stage.block blocks).site .output).isSome = false := by
    simp [Stage.site, blocks]
  simp [selected, h1, h2]

/-- **Exact deployed 28-segment pair-consumption conservation**:
for any deployed geometry lengths `nIn ≥ 2`, `nOut ≥ 1`, and `∀ k, nB k ≥ 23` (covering
deployed IN-C's `≥ 3` slots, all `26` blocks, and `OUT-C`), summing
`OwnedSchedule.scheduledSlotTakes` over all 28 segments equals `sites = 54` identically. -/
theorem jDeployed_total_scheduledSlotTakes (nIn nOut : ℕ) (nB : Fin blocks → ℕ)
    (hIn : 2 ≤ nIn) (hOut : 1 ≤ nOut) (hB : ∀ k, 23 ≤ nB k) :
    OwnedSchedule.scheduledSlotTakes jIncSel nIn 0 +
      (∑ k : Fin blocks, OwnedSchedule.scheduledSlotTakes (selected k.val) (nB k) 0) +
      OwnedSchedule.scheduledSlotTakes jOutcSel nOut 0 = sites := by
  rw [jInc_scheduledSlotTakes nIn hIn, jOutc_scheduledSlotTakes nOut hOut]
  have hsum : (∑ k : Fin blocks, OwnedSchedule.scheduledSlotTakes (selected k.val) (nB k) 0) =
      ∑ _k : Fin blocks, 2 :=
    Finset.sum_congr rfl (fun k _ => jBlk_scheduledSlotTakes k (nB k) (hB k))
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  decide

/-- **Pointwise `OwnedSlot.proveFromPrepared` custody-to-`compactTerminal` bridge**:
when `OwnedSlot.proveFromPrepared` succeeds against `preparedSourceOf msg hm m` with any
filler `f : Fin pairFillerCount → GF` at live cursor `pairs.next < 54`, the exact emitted
slot terminal word equals `out.selected.terminal.value (pairToFp2 (m ⟨pairs.next, hlt⟩))`,
its extension-field image equals `ZK60.J.compactTerminal U ... (m ⟨pairs.next, hlt⟩)`, and
linear ownership strictly advances `pairs.next ↦ pairs.next + 1` (preventing any pair reuse). -/
theorem ownedSlot_custody_matches_compactTerminal {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7)
    (H : HIn → Dig) (P : Exec.Block.BlockParams) (D : Fp2 → HonestClassify.SlotData P)
    (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF)
    (stage : Stage) (lane : Lane) (s : ℕ) (hist : Exec.Block.Hist)
    (acc : Exec.Block.Acc) (tr : Tr) (pairs : LivePairs) (census : Census)
    (out : OwnedSlot.OwnedRun)
    (ha : pairs.agrees (preparedSourceOf msg hm m))
    (hlt : pairs.next < sites)
    (h : OwnedSlot.proveFromPrepared H P D (preparedSourceOf msg hm m)
      stage lane s hist acc tr pairs census = .ok out)
    (ht : out.selected.terminal.eval.Canon)
    (hc : ∀ e ∈ out.selected.terminal.challenges, e.Canon) :
    out.slot.1.terms[out.selected.word]? =
        some (out.selected.terminal.value (pairToFp2 (m ⟨pairs.next, hlt⟩))) ∧
      (out.selected.terminal.value (pairToFp2 (m ⟨pairs.next, hlt⟩))).toK U =
        ZK60.J.compactTerminal U
          ((Exec.Block.oneMinusProd out.selected.terminal.challenges).toK U)
          ((Exec.Block.maskCoef out.selected.terminal.challenges out.selected.terminal.before.length).toK U)
          (out.selected.terminal.eval.toK U) (m ⟨pairs.next, hlt⟩) ∧
      out.pairs.next = pairs.next + 1 ∧
      out.pairs.agrees (preparedSourceOf msg hm m) ∧
      out.census = census ++ [(pairs.next, out.selected.record)] := by
  obtain ⟨pair, hre, him, hpa, hw, _⟩ :=
    OwnedSlot.proveFromPrepared_custody H P D (preparedSourceOf msg hm m) (Fp.ofGF ∘ f)
      stage lane s hist acc tr pairs census out ha h
  obtain ⟨_, _, hnext, hcen, _, _⟩ :=
    OwnedSlot.proveFromPrepared_progress H P D (preparedSourceOf msg hm m)
      stage lane s hist acc tr pairs census out ha h
  have hread := filled_reads_pair msg hm m f ⟨pairs.next, hlt⟩
  have hc0 : pair.c0 = Fp.ofGF (m ⟨pairs.next, hlt⟩).1 :=
    Option.some.inj (hre.symm.trans hread.1)
  have hc1 : pair.c1 = Fp.ofGF (m ⟨pairs.next, hlt⟩).2 :=
    Option.some.inj (him.symm.trans hread.2)
  have hpair : pair = pairToFp2 (m ⟨pairs.next, hlt⟩) := by
    cases pair
    simp only [pairToFp2]
    exact congrArg₂ Fp2.mk hc0 hc1
  rw [hpair] at hw
  exact ⟨hw, selectedTerminal_toK_eq_compactTerminal U hU out.selected.terminal ht hc (m ⟨pairs.next, hlt⟩),
    hnext, hpa, hcen⟩

/-! ## 3. Owned D103 Non-Vacuity Witness -/

/-- Standard D103 non-vacuity spec for `NativeScheduleBridge`:
verifies exact `1 + 26*2 + 1 = 54 = sites` deployed pair-consumption conservation at the
retained Shield3B slot lengths (`4` IN-C, `23` per block, `8` OUT-C) alongside the
discriminating out-of-range `k = 26 → 0` negative control. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k.val < blocks
  honestAccepts k :=
    OwnedSchedule.scheduledSlotTakes (selected k.val) 23 0 = 2 ∧
    OwnedSchedule.scheduledSlotTakes jIncSel 4 0 +
      (∑ j : Fin blocks, OwnedSchedule.scheduledSlotTakes (selected j.val) 23 0) +
      OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = sites ∧
    OwnedSchedule.scheduledSlotTakes (selected blocks) 23 0 = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, (by show (0 : ℕ) < blocks; decide),
    ⟨jBlk_scheduledSlotTakes ⟨0, by decide⟩ 23 (by decide),
     jDeployed_total_scheduledSlotTakes 4 8 (fun _ => 23) (by decide) (by decide) (fun _ => by decide),
     jBlk_out_of_range_scheduledSlotTakes 23⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.NativeScheduleBridge
