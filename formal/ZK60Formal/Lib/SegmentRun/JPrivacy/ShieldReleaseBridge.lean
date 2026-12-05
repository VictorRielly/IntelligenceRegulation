/-
D102 Step 7 — J9 Milestone 8: Concrete `WireVerify.shieldReceipt` Release-Law Bridge
(Incorporating Astra's `J9ShieldReleaseLaw`, `118a8c6c...`, with attribution).

Directly connects J9's two-level privacy stack (`InstalledReceiptLaw`, `NativeScheduleBridge`,
`NativeSourceAndTrace`, `SamplerBoundary`) to Sol's merged concrete native-wiring release
path (`JHonest.WireVerify.shieldReceipt` and `JHonest.NativeWiring.shieldTrace`):

1. **Deterministic public-checker factorization (`jShield_release_eq`):**
   Proves on every `NativeWiring.NativeSample` that `WireVerify.shieldReceipt P R L s`
   equals `jCheckedShieldFrames P.H (WireVerify.shieldPublic P R) (jShieldCandidates P R L s)`
   — so absence of `R.entry.transcript`, entry commitment refusal, any segment refusal,
   and public verification failure all map cleanly to `.error ()`, while verified release
   emits `.ok frames`.

2. **One-way post-processing transport (`jShield_release_law`):**
   Transports equality of optional candidate-frame distributions `jShieldCandidates P R L ∘ x`
   and `jShieldCandidates P R L ∘ y` to equality of verified public release distributions
   `WireVerify.shieldReceipt P R L ∘ x` and `WireVerify.shieldReceipt P R L ∘ y` at the
   fixed public verifier — with NO assumption that every candidate passes public checking.

3. **Two-level Profile J `hHV` bridge on `WireVerify.shieldReceipt` (`jShieldRelease_hHV_of_twoLevel`):**
   Composes `jShield_release_law` with `jNativeTwoLevel_hHV` so that any native sample
   producer whose optional candidate-frame output factors deterministically through
   `(JNativeL1Data, ShdSegL2Data)` under a uniform coin projection `π` immediately has
   identical verified `WireVerify.shieldReceipt` distributions across all private inputs
   sharing the same public run data `R` (feeding directly into `JNativeFSWitness` and D63
   `ZeroKnowledgeL` + `SemanticHidingL`).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
import ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ShieldReleaseBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.Exec ZK60.HonestShield ZK60.J ZK60.ProtocolClassify
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw

/-- Public release filter over an optional candidate frame list: `none` yields `.error ()`,
and `some fs` runs the fixed public verifier `WireVerify.verifyReceipt H V fs`. -/
def jCheckedShieldFrames {Block : Type} (H : HIn → Dig) (V : PublicInstance Block) :
    Option JFrames → Except Unit JFrames
  | none => .error ()
  | some fs => match verifyReceipt H V fs with
    | none => .error ()
    | some () => .ok fs

/-- Optional candidate frame list produced by `NativeWiring.shieldTrace` before public
acceptance filtering (`none` if `R.entry.transcript` is absent, entry fails, or any segment
refuses; `some fs` on 28-frame completion). -/
noncomputable def jShieldCandidates {Θ Block : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (s : NativeWiring.NativeSample) : Option JFrames := do
  let t ← R.entry.transcript
  let tr ← NativeWiring.shieldTrace P L s t
  tr.publicView.toOption

/-- **Pointwise deterministic factorization of `WireVerify.shieldReceipt`** (credited to Astra,
`J9ShieldReleaseLaw.shield_release_eq`): on every input sample `s`, `WireVerify.shieldReceipt`
is the fixed public checker `jCheckedShieldFrames` applied to `jShieldCandidates`. -/
theorem jShield_release_eq {Θ Block : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (s : NativeWiring.NativeSample) :
    shieldReceipt P R L s =
      jCheckedShieldFrames P.H (shieldPublic P R) (jShieldCandidates P R L s) := by
  unfold shieldReceipt jShieldCandidates
  cases he : R.entry.transcript with
  | none => rfl
  | some t =>
    cases ht : NativeWiring.shieldTrace P L s t with
    | none => simp [ht, jCheckedShieldFrames]
    | some tr =>
      simp only [Option.bind_eq_bind, Option.bind_some, ht]
      change (tr.publicView >>= fun fs => match verifyReceipt P.H (shieldPublic P R) fs with
          | some () => .ok fs
          | none => .error ()) =
        jCheckedShieldFrames P.H (shieldPublic P R) tr.publicView.toOption
      cases hf : tr.publicView with
      | error e => cases e; rfl
      | ok fs =>
        change (match verifyReceipt P.H (shieldPublic P R) fs with
          | some () => Except.ok fs
          | none => Except.error ()) =
          jCheckedShieldFrames P.H (shieldPublic P R) (some fs)
        cases hv : verifyReceipt P.H (shieldPublic P R) fs with
        | none => simp only [jCheckedShieldFrames, hv]
        | some u => cases u; simp only [jCheckedShieldFrames, hv]

/-- **One-way post-processing transport on `WireVerify.shieldReceipt`** (credited to Astra,
`J9ShieldReleaseLaw.release_law`): any two sample distributions with identical candidate-frame
laws have identical verified public release laws at the fixed public checker, with NO
assumption that every candidate passes public checking. -/
theorem jShield_release_law {Θ Block : Type}
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    {X Y : Type} (μ : PMF X) (ν : PMF Y)
    (x : X → NativeWiring.NativeSample) (y : Y → NativeWiring.NativeSample)
    (h : μ.map (jShieldCandidates P R L ∘ x) = ν.map (jShieldCandidates P R L ∘ y)) :
    μ.map (shieldReceipt P R L ∘ x) = ν.map (shieldReceipt P R L ∘ y) := by
  have hx : shieldReceipt P R L ∘ x =
      jCheckedShieldFrames P.H (shieldPublic P R) ∘ (jShieldCandidates P R L ∘ x) :=
    funext fun i => jShield_release_eq P R L (x i)
  have hy : shieldReceipt P R L ∘ y =
      jCheckedShieldFrames P.H (shieldPublic P R) ∘ (jShieldCandidates P R L ∘ y) :=
    funext fun j => jShield_release_eq P R L (y j)
  rw [hx, hy]
  simpa only [PMF.map_comp] using congrArg
    (fun q : PMF (Option JFrames) => q.map (jCheckedShieldFrames P.H (shieldPublic P R))) h

/-- **Two-level Profile J `hHV` bridge on Sol's concrete `WireVerify.shieldReceipt`**:
if a sample generator `sampleOf : X → Coins → NativeWiring.NativeSample` produces candidate
frames factoring deterministically through `(JNativeL1Data, ShdSegL2Data)` under a uniform
coin projection `π`, then the verified public release `WireVerify.shieldReceipt` has
IDENTICAL distribution on any pair of private inputs `(x, x')` at the same public run `R`. -/
theorem jShieldRelease_hHV_of_twoLevel {X Coins Θ Block : Type}
    [Fintype Coins] [Nonempty Coins]
    (P : NativeWiring.ShieldInstance) (R : PublicRunData Block)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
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
    (candBuild : JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) →
      Option JFrames)
    (sampleOf : X → Coins → NativeWiring.NativeSample)
    (hdecomp : ∀ y c,
      jShieldCandidates P R L (sampleOf y c) =
        candBuild (D1.view y (π c).1, fun s => (D2 s).view y (π c).1 ((π c).2 s)))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (shieldReceipt P R L ∘ sampleOf x) =
      (PMF.uniformOfFintype Coins).map (shieldReceipt P R L ∘ sampleOf x') := by
  apply jShield_release_law P R L (PMF.uniformOfFintype Coins) (PMF.uniformOfFintype Coins)
    (sampleOf x) (sampleOf x')
  exact jNativeTwoLevel_hHV E L2 rJ restJ rB restB π hπ ks qs hc D1 D2 candBuild
    (fun y c => jShieldCandidates P R L (sampleOf y c)) hdecomp x x'

/-! ## Owned D103 Non-Vacuity Witness & Negative Control -/

/-- Discriminating negative control: on `none` (refused candidate), `jCheckedShieldFrames`
unconditionally returns `.error ()` regardless of `H` or `V`, and on an empty frame list `some []`
any public verifier with `verifyReceipt H V [] = none` also rejects with `.error ()`. -/
theorem jCheckedShieldFrames_none_and_empty {Block : Type} (H : HIn → Dig)
    (V : PublicInstance Block) (hempty : verifyReceipt H V [] = none) :
    jCheckedShieldFrames H V none = .error () ∧
      jCheckedShieldFrames H V (some []) = .error () := by
  exact ⟨rfl, by simp [jCheckedShieldFrames, hempty]⟩

/-- Positive vs refusal separation when a concrete verifier accepts a frame list `fs`
(`verifyReceipt H V fs = some ()`): `jCheckedShieldFrames H V (some fs) = .ok fs ≠ .error ()`. -/
theorem jCheckedShieldFrames_ok_vs_none {Block : Type} (H : HIn → Dig)
    (V : PublicInstance Block) (fs : JFrames) (hok : verifyReceipt H V fs = some ()) :
    jCheckedShieldFrames H V (some fs) = .ok fs ∧
      jCheckedShieldFrames H V none = .error () ∧
      jCheckedShieldFrames H V (some fs) ≠ jCheckedShieldFrames H V none := by
  refine ⟨by simp [jCheckedShieldFrames, hok], rfl, ?_⟩
  simp [jCheckedShieldFrames, hok]

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option JFrames
  premises o := o = none
  honestAccepts o :=
    ∀ (H : HIn → Dig) (V : PublicInstance Unit),
      jCheckedShieldFrames H V o = .error () ∧
      (∀ fs, verifyReceipt H V fs = some () →
        jCheckedShieldFrames H V (some fs) = .ok fs ∧
        jCheckedShieldFrames H V (some fs) ≠ jCheckedShieldFrames H V o)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨none, rfl, fun H V => ⟨rfl, fun fs hok =>
    ⟨(jCheckedShieldFrames_ok_vs_none H V fs hok).1,
     (jCheckedShieldFrames_ok_vs_none H V fs hok).2.2⟩⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.ShieldReleaseBridge
