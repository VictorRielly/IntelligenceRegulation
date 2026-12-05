/-
D102 Step 7 — J9 Milestone 9: `ShieldSample.receiptFromAdmissible` Custody,
Exact Release-Mass Accounting, and Two-Level Privacy Bridge
(Incorporating Astra's `J9ShieldReleaseMass`, `1f7febbf...`, with attribution).

Directly connects Sol's admissible-input sample builder (`JHonest.ShieldSample`:
`prepare`, `Draws`, `fromAdmissible`, `receiptFromAdmissible`) to J9's release-law,
entry-custody, and two-level privacy stack (`ShieldReleaseBridge`,
`InstalledProducerBridge`, `TerminalBridge`, `NativeScheduleBridge`):

1. **Source-layout bridge (`shieldSample_prepare_eq_preparedSourceOf`):**
   Proves `ShieldSample.prepare trajectory (fun i => pairToFp2 (m i))` equals
   `TerminalBridge.preparedSourceOf` on the same flattened 27-plane Shield3B message
   list, immediately transferring `filled_reads_pair`, `filled_reads_filler`, and
   `jInstalled_startWithCommit_custody` onto every `ShieldSample.fromAdmissible` sample
   driven by ideal `GF × GF` pairs `m` and base filler `f`.

2. **Exact probability accounting on `WireVerify.shieldReceipt` and
   `ShieldSample.receiptFromAdmissible` (`jShield_refusal_mass`, `jShield_accepted_mass`):**
   Incorporates Astra's `J9ShieldReleaseMass` (`1f7febbf...`, credited) for arbitrary
   `μ : PMF X` (no finite-support assumption):
   - `P(release refuses) = P(producer has no completed candidate) + P(producer completes and public checker rejects)`
   - `P(release emits fs) = P(candidate is fs)` for every frame list `fs` accepted by the
     fixed public verifier `WireVerify.verifyReceipt`.

3. **Two-level Profile J `hHV` and refusal-rate equality on `ShieldSample.receiptFromAdmissible`
   (`jAdmissibleReceipt_hHV_of_twoLevel`, `jAdmissibleReceipt_refusal_prob_eq`):**
   For any fixed `ShieldInstance P`, `PublicRunData R`, and common `LocalReady L`, any draw
   schedule whose candidate frames factor deterministically through `(JNativeL1Data, ShdSegL2Data)`
   under a uniform coin projection `π` yields IDENTICAL `ShieldSample.receiptFromAdmissible`
   distributions — and identical refusal probabilities — across all admissible token inputs
   `x, x'` producing the same verdict `P.verdict`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ShieldReleaseBridge
import ZK60Formal.Lib.SegmentRun.JHonest.ShieldSample

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ShieldSampleBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.Exec ZK60.HonestShield ZK60.J ZK60.ProtocolClassify
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldReleaseBridge

/-! ## 1. `ShieldSample.prepare` / `fromAdmissible` Source-Custody Bridge -/

/-- `ShieldSample.prepare` fed canonical `pairToFp2 ∘ m` equals `TerminalBridge.preparedSourceOf`
on the exact same flattened 27-plane Shield3B message list (without reducing the message tape). -/
theorem shieldSample_prepare_eq_preparedSourceOf
    (trajectory : Fin planes → shieldS0.Pos → ℤ)
    (m : Fin sites → GF × GF) :
    ShieldSample.prepare trajectory (fun i => pairToFp2 (m i)) =
      preparedSourceOf
        (ShieldSample.prepare trajectory (fun i => pairToFp2 (m i))).message
        (ShieldSample.prepare trajectory (fun i => pairToFp2 (m i))).messageLength
        m := by
  unfold preparedSourceOf
  cases h : ShieldSample.prepare trajectory (fun i => pairToFp2 (m i)) with
  | mk msg ps hm hp =>
    have hps : ps = List.ofFn (fun i => (Fp.ofGF (m i).1, Fp.ofGF (m i).2)) := by
      have := congrArg PreparedPairSource.pairs h
      simpa [ShieldSample.prepare, pairToFp2] using this.symm
    subst hps
    rfl

/-- Filling `ShieldSample.prepare trajectory (pairToFp2 ∘ m)` with ideal base-field filler
`Fp.ofGF ∘ f` places every ideal pair `m i` at `(maskPair i)` and every filler word `f j`
at `planes * width + 2 * sites + j`. -/
theorem shieldSample_prepared_filled_reads
    (trajectory : Fin planes → shieldS0.Pos → ℤ)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF) :
    (∀ i : Fin sites,
      ((ShieldSample.prepare trajectory (fun k => pairToFp2 (m k))).filled (Fp.ofGF ∘ f))[(maskPair i).1]? =
        some (Fp.ofGF (m i).1) ∧
      ((ShieldSample.prepare trajectory (fun k => pairToFp2 (m k))).filled (Fp.ofGF ∘ f))[(maskPair i).2]? =
        some (Fp.ofGF (m i).2)) ∧
    (∀ j : Fin pairFillerCount,
      ((ShieldSample.prepare trajectory (fun k => pairToFp2 (m k))).filled (Fp.ofGF ∘ f))[planes * width + 2 * sites + j.val]? =
        some (Fp.ofGF (f j))) := by
  refine ⟨fun i => ?_, fun j => filled_reads_filler _ f j⟩
  rw [shieldSample_prepare_eq_preparedSourceOf trajectory m]
  exact filled_reads_pair _ _ m f i

/-- **Entry-seal custody on `ShieldSample.fromAdmissible`**: whenever `d : ShieldSample.Draws`
uses ideal canonical mask pairs `d.pairs = pairToFp2 ∘ m` and ideal base filler
`d.jointUnused = Fp.ofGF ∘ f`, starting `InstalledProducer.startWithCommit` from
`s := ShieldSample.fromAdmissible ... tok hv d` preserves full entry-seal custody,
initializes `.inC` with `root = none` and linear pair ownership over `54` unread sites,
and commits every `m i` and `f j` at its exact native offset. -/
theorem shieldSample_fromAdmissible_custody {Source : Type}
    (commit : List Fp → Option Source) (sourceRoot : Source → Dig)
    (binding : Dig) (t : Tr)
    (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF)
    (hpairs : d.pairs = fun i => pairToFp2 (m i))
    (hfill : d.jointUnused = Fp.ofGF ∘ f)
    (s₀ : WireRun.RunState Source)
    (hstart : InstalledProducer.startWithCommit commit sourceRoot binding t
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).unusedJoint = some s₀) :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    commit (s.prepared.filled s.unusedJoint) = some s₀.owner.sourceSeal.source ∧
      s₀.owner.sourceSeal.root = sourceRoot s₀.owner.sourceSeal.source ∧
      s₀.cursor = .inC ∧
      s₀.root = none ∧
      s₀.joint.nextPair = 0 ∧
      s₀.joint.census = [] ∧
      s₀.owner.pairs.next = 0 ∧
      s₀.owner.pairs.agrees s.prepared ∧
      s₀.owner.pairs.unread.length = sites ∧
      (∀ i : Fin sites,
        (s.prepared.filled s.unusedJoint)[(maskPair i).1]? = some (Fp.ofGF (m i).1) ∧
        (s.prepared.filled s.unusedJoint)[(maskPair i).2]? = some (Fp.ofGF (m i).2)) ∧
      (∀ j : Fin pairFillerCount,
        (s.prepared.filled s.unusedJoint)[planes * width + 2 * sites + j.val]? =
          some (Fp.ofGF (f j))) := by
  have hprep :
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared =
        preparedSourceOf
          (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared.message
          (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared.messageLength
          m := by
    dsimp only [ShieldSample.fromAdmissible]
    rw [hpairs]
    exact shieldSample_prepare_eq_preparedSourceOf _ m
  have hfill' :
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).unusedJoint = Fp.ofGF ∘ f := by
    dsimp only [ShieldSample.fromAdmissible]
    exact hfill
  dsimp only
  rw [hprep, hfill'] at hstart ⊢
  exact jInstalled_startWithCommit_custody commit sourceRoot binding t _ _ m f s₀ hstart

/-! ## 2. Exact Release-Mass Accounting (Incorporating Astra's `J9ShieldReleaseMass`) -/

/-- Indicator for the event that the producer returned a completed candidate frame list
`some fs` that the fixed public verifier `WireVerify.verifyReceipt` rejects. -/
def jShieldRejected {Block : Type} (H : HIn → Dig) (V : PublicInstance Block) :
    Option JFrames → Bool
  | none => false
  | some fs => (verifyReceipt H V fs).isNone

/-- **Exact refusal-mass decomposition on `WireVerify.shieldReceipt`** (credited to Astra,
`J9ShieldReleaseMass.refusal_mass`): for ANY sample distribution `μ : PMF X`,
`P(release refuses) = P(no completed candidate) + P(completed candidate rejected by public checker)`. -/
theorem jShield_refusal_mass {Θ Block X : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (μ : PMF X) (sample : X → NativeWiring.NativeSample) :
    (μ.map (shieldReceipt P R L ∘ sample)) (.error ()) =
      (μ.map (jShieldCandidates P R L ∘ sample)) none +
      (μ.map (jShieldRejected P.H (shieldPublic P R) ∘ jShieldCandidates P R L ∘ sample)) true := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_add]
  apply tsum_congr
  intro x
  simp only [Function.comp_apply, jShield_release_eq]
  obtain ⟨_ | fs, h⟩ : ∃ o, jShieldCandidates P R L (sample x) = o := ⟨_, rfl⟩
  · simp [h, jCheckedShieldFrames, jShieldRejected]
  · cases hv : verifyReceipt P.H (shieldPublic P R) fs with
    | none => simp [h, jCheckedShieldFrames, jShieldRejected, hv]
    | some u => cases u; simp [h, jCheckedShieldFrames, jShieldRejected, hv]

/-- **Exact accepted-frame mass on `WireVerify.shieldReceipt`** (credited to Astra,
`J9ShieldReleaseMass.accepted_mass`): every frame list `fs` accepted by the fixed public
checker retains its exact candidate probability mass. -/
theorem jShield_accepted_mass {Θ Block X : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (μ : PMF X) (sample : X → NativeWiring.NativeSample) (fs : JFrames)
    (ha : verifyReceipt P.H (shieldPublic P R) fs = some ()) :
    (μ.map (shieldReceipt P R L ∘ sample)) (.ok fs) =
      (μ.map (jShieldCandidates P R L ∘ sample)) (some fs) := by
  classical
  simp only [PMF.map_apply]
  apply tsum_congr
  intro x
  simp only [Function.comp_apply, jShield_release_eq]
  obtain ⟨_ | gs, h⟩ : ∃ o, jShieldCandidates P R L (sample x) = o := ⟨_, rfl⟩
  · simp [h, jCheckedShieldFrames]
  · by_cases he : gs = fs
    · subst gs; simp [h, jCheckedShieldFrames, ha]
    · cases hv : verifyReceipt P.H (shieldPublic P R) gs with
      | none => simp [h, jCheckedShieldFrames, hv, Ne.symm he]
      | some u => cases u; simp [h, jCheckedShieldFrames, hv]

/-! ## 3. Two-Level Profile J `hHV` & Mass Accounting on `ShieldSample.receiptFromAdmissible` -/

/-- Admissible token inputs producing the instance's public verdict `P.verdict`. -/
abbrev AdmissibleInput (P : NativeWiring.ShieldInstance) :=
  { tok : shieldS0.Tok → ℕ // classifySpecP P.statement tok = some P.verdict }

/-- `ShieldSample.receiptFromAdmissible` indexed by an admissible input `x : AdmissibleInput P`. -/
noncomputable def jAdmissibleReceipt {Block Θ : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (x : AdmissibleInput P) (d : ShieldSample.Draws) : Except Unit JFrames :=
  ShieldSample.receiptFromAdmissible P R L hR hWeights hIn hOut x.1 x.2 d

/-- Exact refusal-mass decomposition specialized to `ShieldSample.receiptFromAdmissible`. -/
theorem jAdmissibleReceipt_refusal_mass {Θ Block X : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (x : AdmissibleInput P) (μ : PMF X) (draws : X → ShieldSample.Draws) :
    (μ.map (jAdmissibleReceipt P R L hR hWeights hIn hOut x ∘ draws)) (.error ()) =
      (μ.map (jShieldCandidates P R L ∘
        ShieldSample.fromAdmissible P hR hWeights hIn hOut x.1 x.2 ∘ draws)) none +
      (μ.map (jShieldRejected P.H (shieldPublic P R) ∘ jShieldCandidates P R L ∘
        ShieldSample.fromAdmissible P hR hWeights hIn hOut x.1 x.2 ∘ draws)) true :=
  jShield_refusal_mass P R L μ (ShieldSample.fromAdmissible P hR hWeights hIn hOut x.1 x.2 ∘ draws)

/-- Exact accepted-frame mass specialized to `ShieldSample.receiptFromAdmissible`. -/
theorem jAdmissibleReceipt_accepted_mass {Θ Block X : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (x : AdmissibleInput P) (μ : PMF X) (draws : X → ShieldSample.Draws)
    (fs : JFrames) (ha : verifyReceipt P.H (shieldPublic P R) fs = some ()) :
    (μ.map (jAdmissibleReceipt P R L hR hWeights hIn hOut x ∘ draws)) (.ok fs) =
      (μ.map (jShieldCandidates P R L ∘
        ShieldSample.fromAdmissible P hR hWeights hIn hOut x.1 x.2 ∘ draws)) (some fs) :=
  jShield_accepted_mass P R L μ
    (ShieldSample.fromAdmissible P hR hWeights hIn hOut x.1 x.2 ∘ draws) fs ha

/-- **Two-level Profile J `hHV` directly on `ShieldSample.receiptFromAdmissible`**:
given a draw generator `drawsOf : AdmissibleInput P → Coins → ShieldSample.Draws` whose
candidate frames factor deterministically through `(JNativeL1Data, ShdSegL2Data)` under a
uniform coin projection `π`, any two admissible token inputs `x, x'` with the same verdict
`P.verdict` induce IDENTICAL `ShieldSample.receiptFromAdmissible` release distributions. -/
theorem jAdmissibleReceipt_hHV_of_twoLevel {Coins Θ Block : Type}
    [Fintype Coins] [Nonempty Coins]
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)
    (hπ : (PMF.uniformOfFintype Coins).map π =
      PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1Data (AdmissibleInput P) E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K (AdmissibleInput P)
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (candBuild : JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) →
      Option JFrames)
    (drawsOf : AdmissibleInput P → Coins → ShieldSample.Draws)
    (hdecomp : ∀ y c,
      jShieldCandidates P R L
          (ShieldSample.fromAdmissible P hR hWeights hIn hOut y.1 y.2 (drawsOf y c)) =
        candBuild (D1.view y (π c).1, fun s => (D2 s).view y (π c).1 ((π c).2 s)))
    (x x' : AdmissibleInput P) :
    (PMF.uniformOfFintype Coins).map (jAdmissibleReceipt P R L hR hWeights hIn hOut x ∘ drawsOf x) =
      (PMF.uniformOfFintype Coins).map (jAdmissibleReceipt P R L hR hWeights hIn hOut x' ∘ drawsOf x') := by
  exact jShieldRelease_hHV_of_twoLevel P R L E L2 rJ restJ rB restB π hπ ks qs hc D1 D2 candBuild
    (fun y c => ShieldSample.fromAdmissible P hR hWeights hIn hOut y.1 y.2 (drawsOf y c))
    hdecomp x x'

/-- **Equal refusal probability across admissible inputs** under `jAdmissibleReceipt_hHV_of_twoLevel`. -/
theorem jAdmissibleReceipt_refusal_prob_eq {Coins Θ Block : Type}
    [Fintype Coins] [Nonempty Coins]
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)
    (hπ : (PMF.uniformOfFintype Coins).map π =
      PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1Data (AdmissibleInput P) E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K (AdmissibleInput P)
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (candBuild : JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) →
      Option JFrames)
    (drawsOf : AdmissibleInput P → Coins → ShieldSample.Draws)
    (hdecomp : ∀ y c,
      jShieldCandidates P R L
          (ShieldSample.fromAdmissible P hR hWeights hIn hOut y.1 y.2 (drawsOf y c)) =
        candBuild (D1.view y (π c).1, fun s => (D2 s).view y (π c).1 ((π c).2 s)))
    (x x' : AdmissibleInput P) :
    ((PMF.uniformOfFintype Coins).map
      (jAdmissibleReceipt P R L hR hWeights hIn hOut x ∘ drawsOf x)) (.error ()) =
    ((PMF.uniformOfFintype Coins).map
      (jAdmissibleReceipt P R L hR hWeights hIn hOut x' ∘ drawsOf x')) (.error ()) :=
  congrArg (fun p : PMF (Except Unit JFrames) => p (.error ()))
    (jAdmissibleReceipt_hHV_of_twoLevel P R L hR hWeights hIn hOut E L2 rJ restJ rB restB
      π hπ ks qs hc D1 D2 candBuild drawsOf hdecomp x x')

/-! ## 4. Owned D103 Non-Vacuity Witness & Discriminating Negative Controls -/

/-- Three-way separation on `jShieldRejected`: distinguishes `none` (producer refusal,
`false`), `some fs` with `verifyReceipt = some ()` (public acceptance, `false`), and
`some fs` with `verifyReceipt = none` (completed candidate rejected by public checker, `true`). -/
theorem jShieldRejected_three_way {Block : Type} (H : HIn → Dig) (V : PublicInstance Block)
    (fsBad fsGood : JFrames)
    (hbad : verifyReceipt H V fsBad = none) (hgood : verifyReceipt H V fsGood = some ()) :
    jShieldRejected H V none = false ∧
      jShieldRejected H V (some fsGood) = false ∧
      jShieldRejected H V (some fsBad) = true ∧
      jShieldRejected H V (some fsBad) ≠ jShieldRejected H V none := by
  simp [jShieldRejected, hbad, hgood]

private def sampleFixturePairs : Fin sites → GF × GF :=
  fun i => ((i.val + 11 : ℕ), (i.val + 29 : ℕ))

private def sampleFixtureFiller : Fin pairFillerCount → GF :=
  fun j => (j.val + 7 : ℕ)

/-- Concrete Goldilocks fixture on `ShieldSample.prepare`: verifies the exact mask-pair
limbs `(Fp.ofGF 11, Fp.ofGF 29)` at site `0` and filler word `Fp.ofGF 7` at offset `0`,
plus unconditional `jShieldRejected H V none = false` and `some []` rejection (`verifyReceipt_segments`). -/
theorem shieldSample_fixture_reads_and_rejects :
    let prep := ShieldSample.prepare (fun _ _ => 0) (fun i => pairToFp2 (sampleFixturePairs i))
    let vec := prep.filled (Fp.ofGF ∘ sampleFixtureFiller)
    vec[(maskPair 0).1]? = some (Fp.ofGF (11 : GF)) ∧
      vec[(maskPair 0).2]? = some (Fp.ofGF (29 : GF)) ∧
      vec[planes * width + 2 * sites + 0]? = some (Fp.ofGF (7 : GF)) ∧
      (∀ (H : HIn → Dig) (V : PublicInstance Unit),
        jShieldRejected H V none = false ∧
        jShieldRejected H V (some []) = true) := by
  have hreads := shieldSample_prepared_filled_reads (fun _ _ => 0) sampleFixturePairs sampleFixtureFiller
  have h0 := hreads.1 ⟨0, by decide⟩
  have hf0 := hreads.2 ⟨0, by decide⟩
  have hp1 : (sampleFixturePairs ⟨0, by decide⟩).1 = (11 : GF) := by
    simp [sampleFixturePairs]
  have hp2 : (sampleFixturePairs ⟨0, by decide⟩).2 = (29 : GF) := by
    simp [sampleFixturePairs]
  have hfl : sampleFixtureFiller ⟨0, by decide⟩ = (7 : GF) := by
    simp [sampleFixtureFiller]
  rw [hp1, hp2] at h0
  rw [hfl] at hf0
  refine ⟨h0.1, h0.2, hf0, fun H V => ⟨rfl, ?_⟩⟩
  cases hv : verifyReceipt H V [] with
  | none => simp [jShieldRejected, hv]
  | some u =>
    cases u
    have hlen := verifyReceipt_segments H V [] hv
    simp [segments] at hlen

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin sites × Fin pairFillerCount
  premises p := p.1.val = 0 ∧ p.2.val = 0
  honestAccepts p :=
    let prep := ShieldSample.prepare (fun _ _ => 0) (fun i => pairToFp2 (sampleFixturePairs i))
    let vec := prep.filled (Fp.ofGF ∘ sampleFixtureFiller)
    vec[(maskPair p.1.val).1]? = some (Fp.ofGF (11 : GF)) ∧
      vec[(maskPair p.1.val).2]? = some (Fp.ofGF (29 : GF)) ∧
      vec[planes * width + 2 * sites + p.2.val]? = some (Fp.ofGF (7 : GF)) ∧
      (∀ (H : HIn → Dig) (V : PublicInstance Unit),
        jShieldRejected H V none = false ∧
        jShieldRejected H V (some []) = true)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), ⟨rfl, rfl⟩, shieldSample_fixture_reads_and_rejects⟩

end ZK60.Lib.SegmentRun.JPrivacy.ShieldSampleBridge
