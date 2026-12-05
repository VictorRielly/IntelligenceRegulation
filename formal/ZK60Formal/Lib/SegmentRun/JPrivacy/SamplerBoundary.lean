/-
D102 Step 7 — J9 Privacy Lane (Milestone 4):
Sampler Boundary Impossibility (`five_words_from_seed`, `jNativeL1_not_uniform_from_seed256`),
Quantitative `ZkRng::fp` Scoped-Endpoint Bias (`484,054` words), and End-to-End Ideal-to-Native
Pipeline (`jNative_full_pipeline_ideal_to_seeded`).

Formalizes the exact boundary between Profile J's ideal uniform `GF` coin model and
concrete native deterministic/byte samplers (incorporating Astra's independently verified
`J9IdealCoinProjection.lean`, 2026-12-05T01:57:28Z):
1. **Impossibility of exact uniform projection from any 256-bit seed:**
   - `uniform_projection_surjective` & `five_words_from_seed`: for any `Seed` with
     `|Seed| ≤ 2^256`, no deterministic map `f : Seed → Fin 5 → GF` can push uniform `Seed`
     forward to uniform `Fin 5 → GF` (since `gP^5 > 2^256`).
   - `jNativeL1_not_uniform_from_seed256`: direct corollary showing NO deterministic 256-bit
     seed expansion can satisfy `hπ` onto `JNativeL1Coins` (projecting onto the first 5
     of the `524,180` J mask-row base words alone already exceeds `2^256`).
   - Consequently, any native 256-bit seeded prover MUST enter J9's privacy statement through
     the explicit computational/statistical transfer `CoinExpanderIndist` (`hSamp`), never
     by claiming exact `hπ` uniformity.
2. **Quantitative `ZkRng::fp` (`u128 % p`) scoped-endpoint additive transfer budget (`484,054` words):**
   - On the retained 3B geometry's scoped endpoint count (`jEndpointReducedWords = 484,054`
     across IN-C/OUT-C A/H site/proximity/U rows, tagged A/H PCS pads, and tagged M
     commitments, excluding separately prepared TE, 26 blocks, J tower, 32-byte salts,
     retries, and the real PRG generator):
   - Proves the additive hybrid transfer budget `jEndpointFpTV = jEndpointReducedWords * zkRngFpWordTV`
     lies strictly in `(2^-78, 2^-77)` (`jEndpointFpTV_bounds`). Because this is a hybrid
     upper bound on independent endpoint words (not a lower bound on observable receipt TV,
     which a downstream projection can contract), the `> 2^-78` inequality establishes a
     limitation of this additive transfer bound relative to D63's `2^-120` receipt target
     rather than a receipt-level distinguishing attack; meeting `2^-120` via this route
     either requires a tighter view-level analysis or rejection-sampled `Coins::base`.
3. **End-to-end J9 ideal-to-native privacy theorem (`jNative_full_pipeline_ideal_to_seeded`):**
   - Composes `jNativeTwoLevel_hHV` (all 60 Level-1 groups, all 5 shared filler classes,
     all 28 Level-2 segments) with `JPrivacy.j_zkL_and_sem_d63` (D63 target on ideal coins)
     and `Level1View.j_zkL_with_samplerTransfer` (explicit additive sampler transfer).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
import ZK60Formal.Lib.SegmentRun.JPrivacy

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.SamplerBoundary

open scoped BigOperators ENNReal
open ZK60.Circuit (GF gP)
open ZK60.Exec
open ZK60.B6b
open ZK60.J (blocks sites segments)
open ZK60.Lib
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.Privacy (PrivacyBudget CoinExpanderIndist protocolMapCoins)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.HonestShield
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.ProtocolClassify.RunShapeP (classifyLeakP)
open ZK60.D76 (LeaksAtMost)

/-! ## 1. Impossibility of Exact Uniform Projection from Any 256-Bit Seed -/

/-- An exact uniform pushforward must be surjective onto the target finite type. -/
theorem uniform_projection_surjective {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : A → B)
    (hf : (PMF.uniformOfFintype A).map f = PMF.uniformOfFintype B) :
    Function.Surjective f := by
  intro b
  have hb := PMF.mem_support_uniformOfFintype b
  rw [← hf] at hb
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff f (PMF.uniformOfFintype A) b).mp hb
  exact ⟨a, ha⟩

/-- No deterministic map from a 256-bit seed (`|Seed| ≤ 2^256`) pushes the uniform seed
distribution forward to the exact uniform distribution on even 5 Goldilocks words
(`gP^5 > 2^256`). -/
theorem five_words_from_seed {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (hseed : Fintype.card Seed ≤ 2 ^ 256) (f : Seed → Fin 5 → GF) :
    (PMF.uniformOfFintype Seed).map f ≠ PMF.uniformOfFintype (Fin 5 → GF) := by
  intro heq
  have hc := (Fintype.card_le_of_surjective f (uniform_projection_surjective f heq)).trans hseed
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  exact (by decide : ¬ gP ^ 5 ≤ 2 ^ 256) hc

/-- Projection of `JNativeL1Coins` onto the first 5 words of the `524,180`-word J mask-row
filler vector. -/
def firstFiveMaskWords {E : JEndpointPcsSpec}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (ω₁ : JNativeL1Coins E rJ restJ rB restB) : Fin 5 → GF :=
  fun i => ω₁.2.1.1 ⟨i.val, Nat.lt_trans i.isLt (by decide : 5 < pairFillerCount)⟩

private theorem card_ge_of_inj_fin5_mask {E : JEndpointPcsSpec}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain} :
    gP ^ 5 ≤ Fintype.card (JNativeL1Coins E rJ restJ rB restB) := by
  have hsurj : Function.Surjective (firstFiveMaskWords (E := E) (rJ := rJ) (restJ := restJ) (rB := rB) (restB := restB)) := by
    intro v
    obtain ⟨ω₀⟩ := (inferInstance : Nonempty (JNativeL1Coins E rJ restJ rB restB))
    let fJ : Fin pairFillerCount → GF := fun j =>
      if h : j.val < 5 then v ⟨j.val, h⟩ else ω₀.2.1.1 j
    refine ⟨(ω₀.1, ((fJ, ω₀.2.1.2), ω₀.2.2)), ?_⟩
    funext i
    simp [firstFiveMaskWords, fJ, i.isLt]
  have hcard := Fintype.card_le_of_surjective _ hsurj
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hcard

/-- **Direct impossibility for Profile J Level-1 coins**: no deterministic map from any
256-bit seed (`|Seed| ≤ 2^256`) can satisfy exact `hπ` uniformity onto `JNativeL1Coins`.
Consequently, native seeded provers must use the explicit `CoinExpanderIndist` transfer. -/
theorem jNativeL1_not_uniform_from_seed256 {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (hseed : Fintype.card Seed ≤ 2 ^ 256)
    (E : JEndpointPcsSpec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (f : Seed → JNativeL1Coins E rJ restJ rB restB) :
    (PMF.uniformOfFintype Seed).map f ≠ PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB) := by
  intro heq
  have hle : gP ^ 5 ≤ 2 ^ 256 :=
    card_ge_of_inj_fin5_mask.trans
      ((Fintype.card_le_of_surjective f (uniform_projection_surjective f heq)).trans hseed)
  exact (by decide : ¬ gP ^ 5 ≤ 2 ^ 256) hle

/-! ## 2. Quantitative `ZkRng::fp` Scoped-Endpoint Union Bound (`484,054` Words) -/

/-- Per-receipt union bound on `ZkRng::fp` (`u128 % p`) total variation across the
`484,054` scoped retained-3B endpoint reduced words (`110,192` IN-C + `373,862` OUT-C). -/
def jEndpointFpTV : ℚ := (jEndpointReducedWords : ℚ) * zkRngFpWordTV

/-- Exact bracket for the scoped retained-3B endpoint additive transfer budget
`jEndpointReducedWords * zkRngFpWordTV`: strictly between `2^-78` and `2^-77` per receipt
(showing a limitation of this word-by-word hybrid upper bound relative to D63's `2^-120`
receipt target, not a lower bound on observable receipt TV). -/
theorem jEndpointFpTV_bounds :
    (1 : ℚ) / (2 ^ 78 : ℚ) < jEndpointFpTV ∧ jEndpointFpTV < (1 : ℚ) / (2 ^ 77 : ℚ) := by
  unfold jEndpointFpTV jEndpointReducedWords jEndpointInCReducedWords jEndpointOutCReducedWords
    zkRngFpWordTV
  constructor <;> norm_num [zkRngFpRem, goldilocksP, zkRngN]

/-- At unit query/request parameters `(q = 1, R = 1)`, the scoped `484,054`-word `ZkRng::fp`
budget term is strictly subunit (`< 1`). -/
theorem zkRngFpBudget_unit_lt_one :
    Budget.total (zkRngFpBudget jEndpointReducedWords) ⟨1, 1⟩ < 1 := by
  simp only [zkRngFpBudget, Budget.total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num [goldilocksP, zkRngN]))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [one_mul]
  exact_mod_cast (by decide :
    jEndpointReducedWords * zkRngFpRem * (goldilocksP - zkRngFpRem) < goldilocksP * zkRngN)

/-! ## 3. Complete Ideal-to-Native J9 Privacy Pipeline -/

/-- **Combined J9 ideal D63 + explicit native sampler transfer theorem**:
given a `JRunFSWitness` on ideal uniform `Coins` (whose `hHV` can be discharged by
`jNativeTwoLevel_hHV` across all 60 Level-1 groups, all 5 shared filler classes, and all
28 Level-2 segments), obtains BOTH:
1. D63 `ZeroKnowledgeL` and `SemanticHidingL` on ideal uniform `Coins` over `jPublishedLeak R geom`, and
2. `ZeroKnowledgeL` and `SemanticHidingL` on any native sampler `expand : NativeCoins → Coins`
   at the explicit additive budget `jPrivacyBudget ++ Bsamp` under `CoinExpanderIndist`. -/
theorem jNative_full_pipeline_ideal_to_seeded {S : ZK60.Block.BlockShape}
    {Q D IdealCoins NativeCoins : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D IdealCoins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JRunFSWitness R P)
    (expand : NativeCoins → IdealCoins) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist P expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  ⟨j_zkL_and_sem_d63 R geom P hf W,
   j_zkL_with_samplerTransfer P (jPublishedLeak R geom) expand jPrivacyBudget Bsamp hSamp
     (j_zkL_and_sem_tight R geom P hf W).1⟩

/-! ## 4. Non-Vacuity Witness -/

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 8 → Fin 5 → GF
  premises _ := Fintype.card (Fin 8) ≤ 2 ^ 256
  honestAccepts f :=
    (PMF.uniformOfFintype (Fin 8)).map f ≠ PMF.uniformOfFintype (Fin 5 → GF) ∧
    (1 : ℚ) / (2 ^ 78 : ℚ) < jEndpointFpTV ∧
    jEndpointFpTV < (1 : ℚ) / (2 ^ 77 : ℚ) ∧
    Budget.total (zkRngFpBudget jEndpointReducedWords) ⟨1, 1⟩ < 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ _ => 0, (by show Fintype.card (Fin 8) ≤ 2 ^ 256; simp only [Fintype.card_fin]; norm_num),
    ⟨five_words_from_seed (by simp only [Fintype.card_fin]; norm_num) _,
     jEndpointFpTV_bounds.1, jEndpointFpTV_bounds.2, zkRngFpBudget_unit_lt_one⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.SamplerBoundary
